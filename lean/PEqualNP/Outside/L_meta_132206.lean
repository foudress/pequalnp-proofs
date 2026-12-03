import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132206_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 4]⟩,
    ⟨.or, [1, 5]⟩,
    ⟨.or, [1, 3]⟩,
    ⟨.and, [2, 7]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [6, 10]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [12, 2]⟩,
    ⟨.or, [7, 8]⟩,
    ⟨.or, [11, 12]⟩,
    ⟨.and, [15, 14]⟩,
    ⟨.and, [13, 0]⟩,
    ⟨.or, [17, 16]⟩], 18⟩

end PEqualNP.Outside.L_meta_132206_aux

theorem PEqualNP.Outside.L_meta_132206 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12664017371064610978 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132206_aux.witness (by decide +kernel)
