import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157189_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 1]⟩,
    ⟨.and, [6, 0]⟩,
    ⟨.not, [5]⟩,
    ⟨.and, [8, 7]⟩,
    ⟨.and, [9, 8]⟩,
    ⟨.or, [10, 3]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_157189_aux

theorem PEqualNP.Outside.L_meta_157189 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374966859426103176 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_157189_aux.witness, PEqualNP.Outside.L_meta_157189_aux.basis, by decide, ?_⟩
  decide +kernel
