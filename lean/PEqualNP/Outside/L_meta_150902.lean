import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_150902_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [5]⟩,
    ⟨.or, [0, 2]⟩,
    ⟨.and, [6, 7]⟩,
    ⟨.and, [4, 8]⟩,
    ⟨.or, [9, 3]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_150902_aux

theorem PEqualNP.Outside.L_meta_150902 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374966859431345920 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_150902_aux.witness, PEqualNP.Outside.L_meta_150902_aux.basis, by decide, ?_⟩
  decide +kernel
