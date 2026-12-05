import HierarchyMemo

open ResourceHierarchy.FiniteGame

set_option maxRecDepth 2000 in
theorem losesTen : runMemo 16 10 10 emptyPosition = false := by native_decide

#print axioms losesTen
