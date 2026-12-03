import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134909_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 1]⟩,
    ⟨.and, [3, 0]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [2, 1]⟩,
    ⟨.or, [6, 8]⟩,
    ⟨.or, [4, 10]⟩,
    ⟨.and, [5, 11]⟩,
    ⟨.and, [9, 8]⟩,
    ⟨.not, [13]⟩,
    ⟨.or, [14, 4]⟩,
    ⟨.and, [15, 10]⟩,
    ⟨.or, [16, 12]⟩], 17⟩

end PEqualNP.Outside.L_meta_134909_aux

theorem PEqualNP.Outside.L_meta_134909 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446697893516509443 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134909_aux.witness (by decide +kernel)
