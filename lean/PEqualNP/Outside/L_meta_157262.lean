import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157262_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 0]⟩,
    ⟨.or, [6, 3]⟩,
    ⟨.or, [2, 7]⟩,
    ⟨.and, [8, 1]⟩,
    ⟨.or, [9, 5]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_157262_aux

theorem PEqualNP.Outside.L_meta_157262 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744072850558152 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_157262_aux.witness, PEqualNP.Outside.L_meta_157262_aux.basis, by decide, ?_⟩
  decide +kernel
