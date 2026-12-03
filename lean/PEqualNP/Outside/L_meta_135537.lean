import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135537_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [0, 1]⟩,
    ⟨.and, [5, 3]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [5, 3]⟩,
    ⟨.and, [2, 9]⟩,
    ⟨.or, [4, 7]⟩,
    ⟨.or, [8, 2]⟩,
    ⟨.and, [10, 4]⟩,
    ⟨.or, [11, 6]⟩,
    ⟨.not, [13]⟩,
    ⟨.and, [15, 14]⟩,
    ⟨.and, [12, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_135537_aux

theorem PEqualNP.Outside.L_meta_135537 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (72605013422235872 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135537_aux.witness (by decide +kernel)
