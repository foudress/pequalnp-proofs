import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_150325_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 1]⟩,
    ⟨.and, [1, 0]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [6, 5]⟩,
    ⟨.and, [8, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_150325_aux

theorem PEqualNP.Outside.L_meta_150325 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8608480567680595060 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_150325_aux.witness, PEqualNP.Outside.L_meta_150325_aux.basis, by decide, ?_⟩
  decide +kernel
