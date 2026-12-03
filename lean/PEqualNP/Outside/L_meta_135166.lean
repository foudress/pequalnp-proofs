import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135166_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 0]⟩,
    ⟨.or, [4, 5]⟩,
    ⟨.and, [4, 5]⟩,
    ⟨.or, [1, 6]⟩,
    ⟨.and, [0, 9]⟩,
    ⟨.and, [1, 7]⟩,
    ⟨.or, [10, 3]⟩,
    ⟨.not, [11]⟩,
    ⟨.and, [12, 13]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [8, 15]⟩,
    ⟨.and, [14, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_135166_aux

theorem PEqualNP.Outside.L_meta_135166 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3683965386228784904 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135166_aux.witness (by decide +kernel)
