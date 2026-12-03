import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132378_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 4]⟩,
    ⟨.and, [1, 6]⟩,
    ⟨.and, [2, 3]⟩,
    ⟨.or, [4, 7]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [5, 10]⟩,
    ⟨.or, [0, 8]⟩,
    ⟨.and, [12, 9]⟩,
    ⟨.and, [5, 7]⟩,
    ⟨.not, [14]⟩,
    ⟨.or, [13, 11]⟩,
    ⟨.and, [16, 15]⟩], 17⟩

end PEqualNP.Outside.L_meta_132378_aux

theorem PEqualNP.Outside.L_meta_132378 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3612466412408979584 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132378_aux.witness (by decide +kernel)
