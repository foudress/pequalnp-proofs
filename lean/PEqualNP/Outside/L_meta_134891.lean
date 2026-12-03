import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134891_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 4]⟩,
    ⟨.or, [3, 2]⟩,
    ⟨.and, [5, 1]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [8, 9]⟩,
    ⟨.and, [0, 4]⟩,
    ⟨.or, [11, 7]⟩,
    ⟨.or, [0, 10]⟩,
    ⟨.not, [12]⟩,
    ⟨.and, [2, 6]⟩,
    ⟨.or, [14, 15]⟩,
    ⟨.and, [16, 13]⟩], 17⟩

end PEqualNP.Outside.L_meta_134891_aux

theorem PEqualNP.Outside.L_meta_134891 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16205324674687565839 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134891_aux.witness (by decide +kernel)
