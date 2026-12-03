import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132412_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 1]⟩,
    ⟨.not, [3]⟩,
    ⟨.or, [6, 0]⟩,
    ⟨.or, [7, 2]⟩,
    ⟨.or, [6, 2]⟩,
    ⟨.and, [8, 9]⟩,
    ⟨.and, [5, 0]⟩,
    ⟨.and, [4, 1]⟩,
    ⟨.and, [12, 10]⟩,
    ⟨.not, [14]⟩,
    ⟨.and, [11, 15]⟩,
    ⟨.or, [13, 16]⟩,
    ⟨.and, [17, 8]⟩], 18⟩

end PEqualNP.Outside.L_meta_132412_aux

theorem PEqualNP.Outside.L_meta_132412 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15914947331833716974 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132412_aux.witness (by decide +kernel)
