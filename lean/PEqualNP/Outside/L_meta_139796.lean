import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_139796_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [0, 2]⟩,
    ⟨.and, [1, 0]⟩,
    ⟨.and, [3, 6]⟩,
    ⟨.and, [8, 4]⟩,
    ⟨.or, [7, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_139796_aux

theorem PEqualNP.Outside.L_meta_139796 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18052829228214814856 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_139796_aux.witness, PEqualNP.Outside.L_meta_139796_aux.basis, by decide, ?_⟩
  decide +kernel
