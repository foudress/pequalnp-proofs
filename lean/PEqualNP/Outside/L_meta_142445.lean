import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_142445_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 3]⟩,
    ⟨.or, [0, 1]⟩,
    ⟨.and, [6, 4]⟩,
    ⟨.or, [7, 8]⟩,
    ⟨.and, [9, 2]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_142445_aux

theorem PEqualNP.Outside.L_meta_142445 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361623820231827680 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_142445_aux.witness, PEqualNP.Outside.L_meta_142445_aux.basis, by decide, ?_⟩
  decide +kernel
