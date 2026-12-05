import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157955_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [5]⟩,
    ⟨.or, [6, 0]⟩,
    ⟨.and, [4, 7]⟩,
    ⟨.or, [8, 3]⟩,
    ⟨.not, [9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_157955_aux

theorem PEqualNP.Outside.L_meta_157955 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (23926468237066495 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_157955_aux.witness, PEqualNP.Outside.L_meta_157955_aux.basis, by decide, ?_⟩
  decide +kernel
