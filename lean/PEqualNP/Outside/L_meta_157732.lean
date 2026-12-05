import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157732_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 4]⟩,
    ⟨.or, [6, 2]⟩,
    ⟨.or, [2, 0]⟩,
    ⟨.and, [3, 4]⟩,
    ⟨.or, [8, 9]⟩,
    ⟨.and, [7, 10]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_157732_aux

theorem PEqualNP.Outside.L_meta_157732 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18445331179792691440 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_157732_aux.witness, PEqualNP.Outside.L_meta_157732_aux.basis, by decide, ?_⟩
  decide +kernel
