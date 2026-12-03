import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135542_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 1]⟩,
    ⟨.or, [2, 5]⟩,
    ⟨.and, [4, 0]⟩,
    ⟨.and, [8, 1]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [9, 7]⟩,
    ⟨.or, [0, 10]⟩,
    ⟨.or, [5, 4]⟩,
    ⟨.and, [12, 13]⟩,
    ⟨.or, [6, 14]⟩,
    ⟨.not, [11]⟩,
    ⟨.and, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_135542_aux

theorem PEqualNP.Outside.L_meta_135542 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (7359707156854066176 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135542_aux.witness (by decide +kernel)
