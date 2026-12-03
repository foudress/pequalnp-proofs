import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132419_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 2]⟩,
    ⟨.and, [4, 1]⟩,
    ⟨.or, [3, 7]⟩,
    ⟨.not, [5]⟩,
    ⟨.or, [8, 9]⟩,
    ⟨.and, [0, 8]⟩,
    ⟨.and, [6, 10]⟩,
    ⟨.not, [12]⟩,
    ⟨.or, [11, 5]⟩,
    ⟨.and, [11, 7]⟩,
    ⟨.or, [4, 14]⟩,
    ⟨.or, [15, 13]⟩,
    ⟨.and, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_132419_aux

theorem PEqualNP.Outside.L_meta_132419 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9852469707428268544 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132419_aux.witness (by decide +kernel)
