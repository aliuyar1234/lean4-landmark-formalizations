"""Verify the finite counterexample using Python integer arithmetic."""
import json
from pathlib import Path

IDENTITY = bytes(range(256))


def inverse(g):
    inv = bytearray(256)
    for i, j in enumerate(g):
        inv[j] = i
    return bytes(inv)


def orbit(seed, successors):
    seen = {seed}
    queue = [seed]
    for g in queue:
        for h in successors(g):
            if h not in seen:
                queue.append(h)
                seen.add(h)
    return queue


def order(g):
    h = g
    n = 1
    while h != IDENTITY:
        h = h.translate(g)
        n += 1
    return n


def class_data():
    with Path(__file__).with_name("generators.json").open() as f:
        gens = [bytes(row) + IDENTITY[len(row):] for row in json.load(f)]
    assert all(sorted(g) == list(IDENTITY) for g in gens)
    group = orbit(IDENTITY, lambda g: (g.translate(s) for s in gens))
    assert len(group) == 11664
    moves = [(s, inverse(s)) for s in gens]
    classes = []
    which = {}
    for g in group:
        if g not in which:
            cl = orbit(g, lambda h: (s_inv.translate(h).translate(s)
                                     for s, s_inv in moves))
            which.update(dict.fromkeys(cl, len(classes)))
            classes.append(cl)
    assert len(which) == len(group)
    orders = [order(cl[0]) for cl in classes]
    twos = [g for cl, n in zip(classes, orders) if n & (n - 1) == 0 for g in cl]
    psi = [0 if n % 2 == 0 else sum(x.translate(cl[0]) == cl[0].translate(x)
                                      for x in twos)
           for cl, n in zip(classes, orders)]
    return classes, which, psi


def check_square(classes, which, psi):
    # Coefficient in Z[G] on each of the 31 conjugacy classes, in BFS order.
    weight = [18, 0, 2, 2, 2, 0, 0, 0, -6, 0, 0, 0, 0, 0, -1, 0, -1,
              0, 2, -6, 0, -1, 0, -1, -9, 3, 3, 0, 0, 0, 0]
    assert len(weight) == len(classes)
    terms = [(inverse(g), a) for cl, a in zip(classes, weight) if a for g in cl]
    for cl, a in zip(classes, weight):
        t = cl[0]
        square_at_t = sum(b * weight[which[t.translate(inv)]]
                          for inv, b in terms)
        assert square_at_t == 648 * a
    trace_numerator = sum(len(cl) * a * v for cl, a, v in zip(classes, weight, psi))
    assert trace_numerator == -11664
    return trace_numerator


def check_gram(classes, which, psi):
    gram = []
    for cl in classes:
        inv = inverse(cl[0])
        gram.append([len(cl) * sum(psi[which[h.translate(inv)]] for h in other)
                     for other in classes])
    assert gram == list(map(list, zip(*gram)))
    # Zero-based class indices in generator-order breadth-first traversal.
    terms = [(0, 32), (2, 3), (4, 4), (8, -9), (16, -2), (19, -10), (26, 7)]
    value = sum(a * b * gram[i][j] for i, a in terms for j, b in terms)
    assert value == -225632
    return value


if __name__ == "__main__":
    classes, which, psi = class_data()
    print("group order =", sum(map(len, classes)))
    print("conjugacy classes =", len(classes))
    print("psi(identity) =", psi[0])
    numerator = check_square(classes, which, psi)
    print("A squared = 648 A; trace numerator =", numerator)
    print("quadratic form =", check_gram(classes, which, psi))
