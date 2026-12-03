import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134908_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [0, 3]⟩,
    ⟨.and, [2, 0]⟩,
    ⟨.and, [6, 5]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [8, 2]⟩,
    ⟨.or, [1, 10]⟩,
    ⟨.or, [5, 4]⟩,
    ⟨.or, [9, 4]⟩,
    ⟨.or, [13, 7]⟩,
    ⟨.not, [12]⟩,
    ⟨.or, [11, 15]⟩,
    ⟨.and, [14, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_134908_aux

theorem PEqualNP.Outside.L_meta_134908 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446358097833009397 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134908_aux.witness (by decide +kernel)
