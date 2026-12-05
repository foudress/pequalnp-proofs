import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158379_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 1]⟩,
    ⟨.not, [4]⟩,
    ⟨.or, [7, 6]⟩,
    ⟨.and, [0, 8]⟩,
    ⟨.or, [1, 9]⟩,
    ⟨.and, [10, 2]⟩,
    ⟨.or, [1, 11]⟩,
    ⟨.and, [12, 0]⟩], 13⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_158379_aux

theorem PEqualNP.Outside.L_meta_158379 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12153149036257913000 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  refine ⟨PEqualNP.Outside.L_meta_158379_aux.witness, PEqualNP.Outside.L_meta_158379_aux.basis, by decide, ?_⟩
  decide +kernel
