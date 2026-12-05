import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_150799_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 0]⟩,
    ⟨.not, [4]⟩,
    ⟨.or, [7, 2]⟩,
    ⟨.or, [5, 8]⟩,
    ⟨.and, [9, 6]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_150799_aux

theorem PEqualNP.Outside.L_meta_150799 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12249977906108869120 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_150799_aux.witness, PEqualNP.Outside.L_meta_150799_aux.basis, by decide, ?_⟩
  decide +kernel
