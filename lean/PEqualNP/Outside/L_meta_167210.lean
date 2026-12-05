import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_167210_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 3]⟩,
    ⟨.or, [6, 2]⟩,
    ⟨.or, [7, 5]⟩,
    ⟨.or, [8, 6]⟩,
    ⟨.and, [9, 4]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [2, 11]⟩,
    ⟨.and, [12, 1]⟩], 13⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_167210_aux

theorem PEqualNP.Outside.L_meta_167210 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13889326430590651596 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  refine ⟨PEqualNP.Outside.L_meta_167210_aux.witness, PEqualNP.Outside.L_meta_167210_aux.basis, by decide, ?_⟩
  decide +kernel
