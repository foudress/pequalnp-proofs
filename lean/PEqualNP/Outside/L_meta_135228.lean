import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135228_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 0]⟩,
    ⟨.or, [4, 3]⟩,
    ⟨.or, [2, 5]⟩,
    ⟨.and, [6, 7]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [8, 0]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [11, 12]⟩,
    ⟨.or, [3, 10]⟩,
    ⟨.and, [1, 4]⟩,
    ⟨.or, [13, 15]⟩,
    ⟨.and, [16, 14]⟩], 17⟩

end PEqualNP.Outside.L_meta_135228_aux

theorem PEqualNP.Outside.L_meta_135228 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15924746977771524106 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135228_aux.witness (by decide +kernel)
