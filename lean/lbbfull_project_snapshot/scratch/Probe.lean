import Mathlib
open MeasureTheory Metric Set
#check @disjoint_disjointed
#check @disjointed_subset
#check @disjointed_le
#check @iUnion_disjointed
#check @MeasurableSet.disjointed
#check @disjointed_apply
#check @Fin.disjointed
#check @disjointed_eq_inf_compl
#check @Convex.addHaar_frontier
#check @convexHull_min
#check @convex_convexHull
#check @subset_convexHull
#check @Rat.cast_sum
#check @Fin.ofNat
#check @IsCompact.convexHull
#check @Set.Finite.isCompact_convexHull
#check @isOpen_biInter_finset
example (f : Fin 5 → Set ℂ) (i : Fin 5) : disjointed f i = f i \ ⋃ j < i, f j := by exact?

