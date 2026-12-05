import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158625_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [3]⟩,
    ⟨.or, [6, 4]⟩,
    ⟨.and, [7, 0]⟩,
    ⟨.and, [8, 1]⟩,
    ⟨.not, [9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_158625_aux

theorem PEqualNP.Outside.L_meta_158625 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8608630101312536439 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_158625_aux.witness, PEqualNP.Outside.L_meta_158625_aux.basis, by decide, ?_⟩
  decide +kernel
