import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134907_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 4]⟩,
    ⟨.or, [2, 5]⟩,
    ⟨.or, [0, 1]⟩,
    ⟨.and, [4, 3]⟩,
    ⟨.or, [7, 8]⟩,
    ⟨.or, [5, 6]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [11, 12]⟩,
    ⟨.or, [2, 13]⟩,
    ⟨.not, [10]⟩,
    ⟨.and, [8, 14]⟩,
    ⟨.or, [16, 15]⟩], 17⟩

end PEqualNP.Outside.L_meta_134907_aux

theorem PEqualNP.Outside.L_meta_134907 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16208154818712953313 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134907_aux.witness (by decide +kernel)
