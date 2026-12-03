import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134924_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [0, 5]⟩,
    ⟨.and, [3, 4]⟩,
    ⟨.not, [4]⟩,
    ⟨.and, [8, 6]⟩,
    ⟨.and, [6, 2]⟩,
    ⟨.or, [2, 9]⟩,
    ⟨.not, [7]⟩,
    ⟨.not, [11]⟩,
    ⟨.or, [13, 10]⟩,
    ⟨.and, [11, 1]⟩,
    ⟨.and, [12, 14]⟩,
    ⟨.or, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_134924_aux

theorem PEqualNP.Outside.L_meta_134924 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13907112336842288621 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134924_aux.witness (by decide +kernel)
