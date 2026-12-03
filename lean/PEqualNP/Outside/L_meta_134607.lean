import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134607_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 3]⟩,
    ⟨.and, [1, 0]⟩,
    ⟨.or, [5, 2]⟩,
    ⟨.not, [4]⟩,
    ⟨.or, [3, 4]⟩,
    ⟨.and, [9, 7]⟩,
    ⟨.or, [11, 8]⟩,
    ⟨.and, [6, 7]⟩,
    ⟨.or, [1, 10]⟩,
    ⟨.and, [12, 14]⟩,
    ⟨.not, [15]⟩,
    ⟨.or, [16, 13]⟩], 17⟩

end PEqualNP.Outside.L_meta_134607_aux

theorem PEqualNP.Outside.L_meta_134607 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9838263725131271991 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134607_aux.witness (by decide +kernel)
