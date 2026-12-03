import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134910_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 5]⟩,
    ⟨.and, [0, 6]⟩,
    ⟨.and, [6, 1]⟩,
    ⟨.and, [8, 4]⟩,
    ⟨.or, [7, 9]⟩,
    ⟨.not, [10]⟩,
    ⟨.and, [1, 2]⟩,
    ⟨.not, [12]⟩,
    ⟨.and, [5, 13]⟩,
    ⟨.or, [3, 12]⟩,
    ⟨.or, [11, 14]⟩,
    ⟨.and, [16, 15]⟩], 17⟩

end PEqualNP.Outside.L_meta_134910_aux

theorem PEqualNP.Outside.L_meta_134910 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4539768337541912000 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134910_aux.witness (by decide +kernel)
