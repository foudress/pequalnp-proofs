import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134883_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 4]⟩,
    ⟨.or, [1, 4]⟩,
    ⟨.and, [2, 5]⟩,
    ⟨.or, [3, 0]⟩,
    ⟨.and, [9, 1]⟩,
    ⟨.or, [7, 2]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [11, 5]⟩,
    ⟨.not, [13]⟩,
    ⟨.or, [8, 14]⟩,
    ⟨.or, [15, 10]⟩,
    ⟨.or, [12, 2]⟩,
    ⟨.and, [17, 16]⟩], 18⟩

end PEqualNP.Outside.L_meta_134883_aux

theorem PEqualNP.Outside.L_meta_134883 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17649885085043838859 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134883_aux.witness (by decide +kernel)
