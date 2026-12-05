import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_143972_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [5]⟩,
    ⟨.not, [0]⟩,
    ⟨.or, [6, 3]⟩,
    ⟨.and, [1, 7]⟩,
    ⟨.or, [8, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_143972_aux

theorem PEqualNP.Outside.L_meta_143972 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18394107449905774591 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_143972_aux.witness, PEqualNP.Outside.L_meta_143972_aux.basis, by decide, ?_⟩
  decide +kernel
