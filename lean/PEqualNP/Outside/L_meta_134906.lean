import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134906_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 1]⟩,
    ⟨.or, [0, 6]⟩,
    ⟨.and, [4, 3]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [9, 8]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [5, 3]⟩,
    ⟨.and, [2, 0]⟩,
    ⟨.or, [13, 10]⟩,
    ⟨.or, [11, 6]⟩,
    ⟨.and, [14, 15]⟩,
    ⟨.and, [12, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_134906_aux

theorem PEqualNP.Outside.L_meta_134906 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14749765628382475520 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134906_aux.witness (by decide +kernel)
