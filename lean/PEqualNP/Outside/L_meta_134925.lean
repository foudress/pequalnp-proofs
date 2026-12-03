import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134925_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 0]⟩,
    ⟨.not, [2]⟩,
    ⟨.or, [5, 3]⟩,
    ⟨.and, [8, 7]⟩,
    ⟨.or, [6, 9]⟩,
    ⟨.not, [10]⟩,
    ⟨.and, [7, 1]⟩,
    ⟨.and, [5, 6]⟩,
    ⟨.or, [12, 13]⟩,
    ⟨.or, [0, 4]⟩,
    ⟨.or, [11, 14]⟩,
    ⟨.and, [16, 15]⟩], 17⟩

end PEqualNP.Outside.L_meta_134925_aux

theorem PEqualNP.Outside.L_meta_134925 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18373748219856226474 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134925_aux.witness (by decide +kernel)
