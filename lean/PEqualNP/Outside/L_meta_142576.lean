import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_142576_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 0]⟩,
    ⟨.or, [3, 4]⟩,
    ⟨.or, [6, 7]⟩,
    ⟨.and, [2, 8]⟩,
    ⟨.not, [9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_142576_aux

theorem PEqualNP.Outside.L_meta_142576 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1085102936168534015 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 9 := by
  refine ⟨PEqualNP.Outside.L_meta_142576_aux.witness, PEqualNP.Outside.L_meta_142576_aux.basis, by decide, ?_⟩
  decide +kernel
