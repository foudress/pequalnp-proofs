import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_140676_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 3]⟩,
    ⟨.not, [2]⟩,
    ⟨.or, [6, 7]⟩,
    ⟨.not, [1]⟩,
    ⟨.and, [9, 8]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_140676_aux

theorem PEqualNP.Outside.L_meta_140676 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2522898712636891907 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_140676_aux.witness, PEqualNP.Outside.L_meta_140676_aux.basis, by decide, ?_⟩
  decide +kernel
