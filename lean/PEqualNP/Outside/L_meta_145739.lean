import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_145739_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [0, 3]⟩,
    ⟨.and, [4, 2]⟩,
    ⟨.or, [7, 6]⟩,
    ⟨.not, [1]⟩,
    ⟨.or, [8, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_145739_aux

theorem PEqualNP.Outside.L_meta_145739 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18445617881744670651 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_145739_aux.witness, PEqualNP.Outside.L_meta_145739_aux.basis, by decide, ?_⟩
  decide +kernel
