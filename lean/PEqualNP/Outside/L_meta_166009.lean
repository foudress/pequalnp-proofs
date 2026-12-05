import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166009_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [0]⟩,
    ⟨.and, [6, 5]⟩,
    ⟨.and, [7, 2]⟩,
    ⟨.and, [8, 6]⟩,
    ⟨.or, [9, 1]⟩,
    ⟨.and, [10, 4]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_166009_aux

theorem PEqualNP.Outside.L_meta_166009 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15914595186656411648 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_166009_aux.witness, PEqualNP.Outside.L_meta_166009_aux.basis, by decide, ?_⟩
  decide +kernel
