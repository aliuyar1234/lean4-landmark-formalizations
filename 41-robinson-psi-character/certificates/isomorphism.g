# Run after lean_group_action.py; compares the Lean group with the group of generators.json.
rowsL := EvalString(StringFile("leangens.json"));
L := Group(List(rowsL, PermList));
rowsP := EvalString(StringFile("generators.json"));
P := Group(List(rowsP, row -> PermList(row + 1)));
Print("sizes ", Size(L), " ", Size(P), "\n");
iso := IsomorphismGroups(L, P);
Print("isomorphic ", iso <> fail, "\n");
QUIT;
