import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_161637_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [1]⟩,
    ⟨.and, [2, 0]⟩,
    ⟨.and, [7, 6]⟩,
    ⟨.and, [3, 4]⟩,
    ⟨.or, [8, 5]⟩,
    ⟨.and, [10, 9]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_161637_aux

theorem PEqualNP.Outside.L_meta_161637 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374686480208494592 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_161637_aux.witness, PEqualNP.Outside.L_meta_161637_aux.basis, by decide, ?_⟩
  decide +kernel
