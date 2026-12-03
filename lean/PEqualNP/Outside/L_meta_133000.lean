import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133000_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 1]⟩,
    ⟨.and, [2, 1]⟩,
    ⟨.or, [2, 5]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [9, 0]⟩,
    ⟨.and, [3, 7]⟩,
    ⟨.and, [6, 10]⟩,
    ⟨.or, [12, 8]⟩,
    ⟨.or, [12, 4]⟩,
    ⟨.and, [13, 14]⟩,
    ⟨.not, [11]⟩,
    ⟨.and, [16, 15]⟩], 17⟩

end PEqualNP.Outside.L_meta_133000_aux

theorem PEqualNP.Outside.L_meta_133000 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4611451308128087948 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133000_aux.witness (by decide +kernel)
