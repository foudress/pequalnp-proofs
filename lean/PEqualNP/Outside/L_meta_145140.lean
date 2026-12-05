import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_145140_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 5]⟩,
    ⟨.and, [6, 4]⟩,
    ⟨.or, [1, 2]⟩,
    ⟨.or, [7, 8]⟩], 9⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_145140_aux

theorem PEqualNP.Outside.L_meta_145140 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374401693224598780 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_145140_aux.witness, PEqualNP.Outside.L_meta_145140_aux.basis, by decide, ?_⟩
  decide +kernel
