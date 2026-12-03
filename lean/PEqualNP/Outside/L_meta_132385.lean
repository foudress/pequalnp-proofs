import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132385_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 2]⟩,
    ⟨.or, [2, 5]⟩,
    ⟨.or, [7, 0]⟩,
    ⟨.not, [3]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [4, 1]⟩,
    ⟨.and, [0, 7]⟩,
    ⟨.and, [12, 11]⟩,
    ⟨.or, [10, 13]⟩,
    ⟨.or, [9, 5]⟩,
    ⟨.or, [6, 14]⟩,
    ⟨.and, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_132385_aux

theorem PEqualNP.Outside.L_meta_132385 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18062522518532849797 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132385_aux.witness (by decide +kernel)
