import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135499_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 1]⟩,
    ⟨.not, [0]⟩,
    ⟨.and, [4, 7]⟩,
    ⟨.or, [4, 3]⟩,
    ⟨.or, [8, 6]⟩,
    ⟨.not, [10]⟩,
    ⟨.and, [9, 6]⟩,
    ⟨.or, [3, 7]⟩,
    ⟨.and, [11, 13]⟩,
    ⟨.or, [11, 12]⟩,
    ⟨.or, [14, 5]⟩,
    ⟨.and, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_135499_aux

theorem PEqualNP.Outside.L_meta_135499 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16927622796178112277 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135499_aux.witness (by decide +kernel)
