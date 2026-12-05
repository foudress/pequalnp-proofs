import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_145104_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [0]⟩,
    ⟨.or, [6, 3]⟩,
    ⟨.or, [7, 2]⟩,
    ⟨.or, [4, 2]⟩,
    ⟨.and, [9, 8]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_145104_aux

theorem PEqualNP.Outside.L_meta_145104 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18443912766842859760 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_145104_aux.witness, PEqualNP.Outside.L_meta_145104_aux.basis, by decide, ?_⟩
  decide +kernel
