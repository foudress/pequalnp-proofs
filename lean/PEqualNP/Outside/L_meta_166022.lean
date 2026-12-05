import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166022_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 0]⟩,
    ⟨.or, [6, 1]⟩,
    ⟨.or, [3, 7]⟩,
    ⟨.and, [3, 5]⟩,
    ⟨.and, [9, 3]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [10, 11]⟩,
    ⟨.or, [12, 4]⟩], 13⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_166022_aux

theorem PEqualNP.Outside.L_meta_166022 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446743060097204243 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  refine ⟨PEqualNP.Outside.L_meta_166022_aux.witness, PEqualNP.Outside.L_meta_166022_aux.basis, by decide, ?_⟩
  decide +kernel
