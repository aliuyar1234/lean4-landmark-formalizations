# GAP 4, run in this directory. The two permutations also define the
# group used by the independent, standard-library Python verification.
VerifyPsi := function()
    local input, rows, g, tbl, classes, sizes, psi, cls, y, central, coeff,
          chi, mult, orders, power, hist, v, j;
    # GAP and JSON share this literal list-of-integers syntax.
    input := StringFile("generators.json");
    rows := EvalString(input);
    g := Group(List(rows, row -> PermList(row + 1)));
    tbl := CharacterTable(g);
    classes := ConjugacyClasses(tbl);
    sizes := SizesConjugacyClasses(tbl);
    psi := [];
    for cls in classes do
        y := Representative(cls);
        if IsEvenInt(Order(y)) then
            Add(psi, 0);
        else
            central := ConjugacyClasses(Centralizer(g, y));
            Add(psi, Sum(Filtered(central, function(c)
                local n;
                n := Order(Representative(c));
                return n = 2^Valuation(n,2);
            end), Size));
        fi;
    od;
    coeff := List(Irr(tbl), chi -> ScalarProduct(tbl, chi, ClassFunction(tbl,psi)));
    chi := Irr(tbl)[Position(coeff, -1)];
    orders := OrdersClassRepresentatives(tbl);
    power := PowerMap(tbl, 2^Valuation(Lcm(orders), 2));
    hist := List(Set(chi{power}), v -> [v, Sum(sizes{Filtered([1..Length(sizes)],j -> chi[power[j]] = v)})]);
    mult := Sum(hist, pair -> Product(pair))/Size(g);
    if not (Size(g)=11664 and IsSolvableGroup(g) and psi[1]=1216 and chi[1]=18 and
            Minimum(coeff)=-1 and Number(coeff,IsNegRat)=1 and mult=-1) then
        Error("counterexample checks failed");
    fi;
    Print("Order ",Size(g),", degree ",chi[1],", multiplicity ",mult,"\n");
    Print("Value/count pairs ",hist,"\n");
end;;
VerifyPsi();;
QUIT;
