import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166230_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 5]⟩,
    ⟨.or, [4, 6]⟩,
    ⟨.and, [3, 7]⟩,
    ⟨.or, [8, 1]⟩,
    ⟨.and, [9, 4]⟩,
    ⟨.or, [0, 10]⟩,
    ⟨.and, [11, 9]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_166230_aux

theorem PEqualNP.Outside.L_meta_166230 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18432294880304474248 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_166230_aux.witness, PEqualNP.Outside.L_meta_166230_aux.basis, by decide, ?_⟩
  decide +kernel
