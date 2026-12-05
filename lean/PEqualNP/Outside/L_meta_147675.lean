import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147675_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 4]⟩,
    ⟨.not, [2]⟩,
    ⟨.and, [5, 7]⟩,
    ⟨.or, [8, 6]⟩,
    ⟨.not, [9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_147675_aux

theorem PEqualNP.Outside.L_meta_147675 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (264913835524095 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_147675_aux.witness, PEqualNP.Outside.L_meta_147675_aux.basis, by decide, ?_⟩
  decide +kernel
