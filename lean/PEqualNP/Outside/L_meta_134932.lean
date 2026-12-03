import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134932_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 2]⟩,
    ⟨.and, [4, 5]⟩,
    ⟨.and, [2, 0]⟩,
    ⟨.and, [7, 2]⟩,
    ⟨.or, [1, 3]⟩,
    ⟨.not, [4]⟩,
    ⟨.or, [0, 6]⟩,
    ⟨.and, [10, 12]⟩,
    ⟨.not, [13]⟩,
    ⟨.or, [8, 11]⟩,
    ⟨.and, [14, 15]⟩,
    ⟨.or, [9, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_134932_aux

theorem PEqualNP.Outside.L_meta_134932 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361376782558692663 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134932_aux.witness (by decide +kernel)
