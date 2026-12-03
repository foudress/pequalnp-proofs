import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134856_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 2]⟩,
    ⟨.and, [0, 3]⟩,
    ⟨.and, [4, 3]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [1, 0]⟩,
    ⟨.or, [10, 8]⟩,
    ⟨.not, [11]⟩,
    ⟨.or, [7, 4]⟩,
    ⟨.or, [13, 10]⟩,
    ⟨.or, [5, 12]⟩,
    ⟨.or, [9, 14]⟩,
    ⟨.and, [16, 15]⟩], 17⟩

end PEqualNP.Outside.L_meta_134856_aux

theorem PEqualNP.Outside.L_meta_134856 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446650099832923911 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134856_aux.witness (by decide +kernel)
