import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134876_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 2]⟩,
    ⟨.or, [5, 4]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [8, 6]⟩,
    ⟨.or, [3, 8]⟩,
    ⟨.or, [10, 2]⟩,
    ⟨.not, [11]⟩,
    ⟨.or, [0, 9]⟩,
    ⟨.and, [13, 1]⟩,
    ⟨.and, [4, 12]⟩,
    ⟨.or, [5, 14]⟩,
    ⟨.and, [16, 10]⟩,
    ⟨.or, [17, 15]⟩], 18⟩

end PEqualNP.Outside.L_meta_134876_aux

theorem PEqualNP.Outside.L_meta_134876 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18379188982070103240 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134876_aux.witness (by decide +kernel)
