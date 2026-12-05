import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_160445_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [2]⟩,
    ⟨.and, [0, 3]⟩,
    ⟨.not, [4]⟩,
    ⟨.or, [7, 6]⟩,
    ⟨.and, [5, 8]⟩,
    ⟨.or, [9, 10]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_160445_aux

theorem PEqualNP.Outside.L_meta_160445 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12614582554906832655 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_160445_aux.witness, PEqualNP.Outside.L_meta_160445_aux.basis, by decide, ?_⟩
  decide +kernel
