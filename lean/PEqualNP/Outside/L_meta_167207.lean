import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_167207_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 5]⟩,
    ⟨.or, [6, 5]⟩,
    ⟨.not, [0]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [4, 2]⟩,
    ⟨.or, [9, 10]⟩,
    ⟨.and, [11, 8]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_167207_aux

theorem PEqualNP.Outside.L_meta_167207 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (5787125522535354641 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_167207_aux.witness, PEqualNP.Outside.L_meta_167207_aux.basis, by decide, ?_⟩
  decide +kernel
