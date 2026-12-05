import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_142612_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 2]⟩,
    ⟨.or, [5, 6]⟩,
    ⟨.and, [0, 3]⟩,
    ⟨.or, [8, 7]⟩,
    ⟨.or, [1, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_142612_aux

theorem PEqualNP.Outside.L_meta_142612 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073423089388 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_142612_aux.witness, PEqualNP.Outside.L_meta_142612_aux.basis, by decide, ?_⟩
  decide +kernel
