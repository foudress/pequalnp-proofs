import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_139537_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 3]⟩,
    ⟨.and, [6, 5]⟩,
    ⟨.and, [5, 0]⟩,
    ⟨.or, [8, 4]⟩,
    ⟨.and, [9, 7]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_139537_aux

theorem PEqualNP.Outside.L_meta_139537 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18432294876012871680 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_139537_aux.witness, PEqualNP.Outside.L_meta_139537_aux.basis, by decide, ?_⟩
  decide +kernel
