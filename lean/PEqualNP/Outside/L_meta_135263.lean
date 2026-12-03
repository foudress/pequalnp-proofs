import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135263_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 5]⟩,
    ⟨.or, [1, 4]⟩,
    ⟨.and, [2, 3]⟩,
    ⟨.or, [2, 0]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [9, 6]⟩,
    ⟨.and, [7, 11]⟩,
    ⟨.and, [1, 8]⟩,
    ⟨.and, [3, 10]⟩,
    ⟨.not, [12]⟩,
    ⟨.or, [5, 14]⟩,
    ⟨.and, [16, 15]⟩,
    ⟨.or, [17, 13]⟩], 18⟩

end PEqualNP.Outside.L_meta_135263_aux

theorem PEqualNP.Outside.L_meta_135263 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13836732851019629824 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135263_aux.witness (by decide +kernel)
