import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132454_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 5]⟩,
    ⟨.and, [3, 1]⟩,
    ⟨.and, [0, 2]⟩,
    ⟨.or, [7, 6]⟩,
    ⟨.not, [9]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [2, 10]⟩,
    ⟨.or, [6, 8]⟩,
    ⟨.or, [1, 13]⟩,
    ⟨.and, [12, 14]⟩,
    ⟨.and, [5, 10]⟩,
    ⟨.or, [16, 11]⟩,
    ⟨.and, [15, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_132454_aux

theorem PEqualNP.Outside.L_meta_132454 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (5787232088978374732 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132454_aux.witness (by decide +kernel)
