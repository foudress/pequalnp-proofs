import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146693_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 2]⟩,
    ⟨.not, [3]⟩,
    ⟨.and, [7, 5]⟩,
    ⟨.or, [4, 8]⟩,
    ⟨.and, [6, 9]⟩,
    ⟨.or, [4, 10]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_146693_aux

theorem PEqualNP.Outside.L_meta_146693 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446463290222510080 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 9 := by
  refine ⟨PEqualNP.Outside.L_meta_146693_aux.witness, PEqualNP.Outside.L_meta_146693_aux.basis, by decide, ?_⟩
  decide +kernel
