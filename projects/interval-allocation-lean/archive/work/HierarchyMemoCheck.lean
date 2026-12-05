import HierarchyMemo

open ResourceHierarchy.FiniteGame

set_option maxRecDepth 2000 in
theorem losesEight : runMemo 12 8 8 emptyPosition = false := by native_decide

#print axioms losesEight
