import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148415_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 4]⟩,
    ⟨.or, [0, 3]⟩,
    ⟨.or, [6, 5]⟩,
    ⟨.and, [8, 7]⟩,
    ⟨.or, [2, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_148415_aux

theorem PEqualNP.Outside.L_meta_148415 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18445336677350833400 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_148415_aux.witness, PEqualNP.Outside.L_meta_148415_aux.basis, by decide, ?_⟩
  decide +kernel
