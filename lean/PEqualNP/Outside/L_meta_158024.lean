import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158024_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 1]⟩,
    ⟨.not, [0]⟩,
    ⟨.or, [6, 7]⟩,
    ⟨.and, [8, 3]⟩,
    ⟨.not, [9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_158024_aux

theorem PEqualNP.Outside.L_meta_158024 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (71777214865023743 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_158024_aux.witness, PEqualNP.Outside.L_meta_158024_aux.basis, by decide, ?_⟩
  decide +kernel
