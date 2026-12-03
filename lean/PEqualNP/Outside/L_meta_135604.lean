import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135604_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 0]⟩,
    ⟨.or, [2, 1]⟩,
    ⟨.and, [3, 5]⟩,
    ⟨.not, [1]⟩,
    ⟨.and, [9, 8]⟩,
    ⟨.and, [6, 8]⟩,
    ⟨.or, [10, 6]⟩,
    ⟨.or, [2, 9]⟩,
    ⟨.and, [11, 7]⟩,
    ⟨.not, [12]⟩,
    ⟨.and, [13, 15]⟩,
    ⟨.or, [16, 14]⟩], 17⟩

end PEqualNP.Outside.L_meta_135604_aux

theorem PEqualNP.Outside.L_meta_135604 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18158769132147855697 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135604_aux.witness (by decide +kernel)
